import OMAStatements.S_mo_141868

theorem OMA.solution : type_of% @OMA.S_mo_141868.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ K push v dv hv hdv u pullback
    have hp : pullback = v := by
      funext t
      simp [pullback, u]
    rw [hp]
    refine ⟨hv, ?_⟩
    have : deriv v = dv := funext fun t => (hv t).deriv
    rw [this]
    exact hdv
  · intro X E _ _ D V u v du dv huv hD hu hv hdv
    have key : ∀ t x, du t x (1, 0) + du t x (0, V t x) = dv t x := by
      intro t x
      have h1 : HasDerivAt (fun s => (s, D s x)) ((1 : ℝ), V t x) t :=
        (hasDerivAt_id t).prodMk (hD t x)
      have h2 : HasDerivAt (fun s => u (s, D s x)) (du t x ((1 : ℝ), V t x)) t :=
        (hu t x).comp_hasDerivAt t h1
      have h3 : (fun s => u (s, D s x)) = fun s => v s x := funext fun s => huv s x
      rw [h3] at h2
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      exact h2.unique (hv t x)
    refine ⟨key, fun x => ?_⟩
    simp_rw [key]
    exact hdv x
  · intro d w hd0 hw hwc D u
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; simp [D, hd0]
    · intro t x; simp [D, u]
    · intro t x
      simpa [D] using (hw t).const_add x
    · intro t x
      simpa [u] using (hw t).const_sub x
    · intro t x
      simpa [u] using (hasDerivAt_id x).sub_const (d t)
    · intro h
      apply hwc
      have e : w = fun t => -(-w t) := by funext t; simp
      rw [e]
      exact h.neg
    · simp only [neg_add_cancel]
      exact continuous_const
