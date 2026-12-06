import OMAStatements.S_mo_374097

open OMA.S_mo_374097
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_374097.main := by
  intro n hn
  have hs : ∀ e : Emb n, ContDiff ℝ ∞ (fun x => inner ℝ (deriv e.f x) (deriv e.f x)) := by
    intro e
    have hd : ContDiff ℝ ∞ (deriv e.f) := (contDiff_infty_iff_deriv.mp e.smooth).2
    exact hd.inner ℝ hd
  have hp : ∀ e : Emb n, ∀ x, 0 < inner ℝ (deriv e.f x) (deriv e.f x) := by
    intro e x
    have := e.regular x
    rw [real_inner_self_eq_norm_sq]
    positivity
  refine ⟨fun e => ⟨fun x => inner ℝ (deriv e.f x) (deriv e.f x), hs e, hp e⟩, ?_, fun e x => rfl⟩
  apply continuous_induced_rng.2
  have h1 : Continuous (fun e : Emb n => (jet e).2) :=
    continuous_snd.comp continuous_induced_dom
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h2 : Continuous (fun p : Emb n × ℝ => (jet p.1).2 p.2) :=
    continuous_eval.comp ((h1.comp continuous_fst).prodMk continuous_snd)
  exact h2.inner h2
