import OMAStatements.S_mo_283945

open Filter Polynomial OMA.S_mo_283945
open scoped BigOperators Topology

theorem OMA.solution : type_of% @OMA.S_mo_283945.main := by
  classical
  constructor
  · intro ι _ a b K ha z w
    have roots_eq (t : ℂ) :
        (∏ i, (X - C (a i * t + b i))).roots =
          (Finset.univ : Finset ι).val.map (fun i => a i * t + b i) := by
      rw [roots_prod _ _ (monic_prod_X_sub_C _ _).ne_zero]
      simp only [roots_X_sub_C, Multiset.bind_singleton]
    rw [roots_eq z, roots_eq w, Multiset.rel_map]
    apply Multiset.rel_refl_of_refl_on
    intro i _
    rw [dist_eq_norm, dist_eq_norm z w]
    have hsub : a i * z + b i - (a i * w + b i) = a i * (z - w) := by ring
    rw [hsub, norm_mul]
    exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
  · intro P K hK₀ hK₁ hP hcon
    have matched (z w u : ℂ) (hu : u ∈ (P z).roots) :
        ∃ v ∈ (P w).roots, dist u v ≤ K * dist z w :=
      Multiset.exists_mem_of_rel_of_mem (hcon z w) hu
    constructor
    · let M : ℝ := ∑ v ∈ (P 0).roots.toFinset, ‖v‖
      have hM (v : ℂ) (hv : v ∈ (P 0).roots) : ‖v‖ ≤ M :=
        Finset.single_le_sum (fun v _ => norm_nonneg v) (Multiset.mem_toFinset.mpr hv)
      refine ⟨M / (1 - K), ?_⟩
      intro z hz u hu
      obtain ⟨v, hv, huv⟩ := matched z 0 u hu
      rw [dist_zero_right] at huv
      have hlarge := (div_lt_iff₀ (sub_pos.mpr hK₁)).mp hz
      calc
        ‖u‖ ≤ ‖v‖ + K * ‖z‖ := norm_le_norm_add_const_of_dist_le huv
        _ ≤ M + K * ‖z‖ := add_le_add (hM v hv) le_rfl
        _ < ‖z‖ := by linarith only [hlarge]
    · intro w hw z
      have hwroot : w ∈ (P w).roots := (mem_roots (hP w)).mpr hw
      have next (t : ℂ) : ∃ u ∈ (P t).roots, dist u w ≤ K * dist t w := by
        obtain ⟨u, hu, hwu⟩ := matched w t w hwroot
        exact ⟨u, hu, by simpa only [dist_comm w u, dist_comm w t] using hwu⟩
      choose step hstep_mem hstep_dist using next
      let x : ℕ → ℂ := fun n => Nat.rec z (fun _ t => step t) n
      have hbound (n : ℕ) : dist (x n) w ≤ K ^ n * dist z w := by
        induction n with
        | zero => simp [x]
        | succ n ih =>
          calc
            dist (x (n + 1)) w ≤ K * dist (x n) w := hstep_dist (x n)
            _ ≤ K * (K ^ n * dist z w) := mul_le_mul_of_nonneg_left ih hK₀
            _ = K ^ (n + 1) * dist z w := by rw [pow_succ', mul_assoc]
      refine ⟨x, rfl, fun n => hstep_mem (x n), tendsto_iff_dist_tendsto_zero.mpr ?_⟩
      apply squeeze_zero (fun _ => dist_nonneg) hbound
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hK₀ hK₁).mul_const (dist z w)
