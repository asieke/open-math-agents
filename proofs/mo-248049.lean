import OMAStatements.S_mo_248049

namespace OMA.S_mo_248049

theorem binary_pair_constraints (x y p : Bool) :
    (binary p ≤ binary x ∧ binary p ≤ binary y ∧
      binary x + binary y - 1 ≤ binary p) ↔ p = (x && y) := by
  cases x <;> cases y <;> cases p <;> norm_num [binary]

theorem linear_and_eq_quadratic {m : ℕ} (a : Fin m → Fin m → ℝ) (z : Fin m → Bool) :
    linear a (fun i j => z i && z j) = quadratic a z := by
  unfold linear quadratic
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  cases hi : z i <;> cases hj : z j <;> simp [binary, hi, hj]

end OMA.S_mo_248049

open OMA.S_mo_248049

theorem OMA.solution : type_of% @OMA.S_mo_248049.main := by
  classical
  intro m a b _ha _hb h₀
  have hFeasible (z : Fin m → Bool) (w : Fin m → Fin m → Bool) :
      feasible z w ↔ ∀ i j, w i j = (z i && z j) := by
    simp only [feasible, binary_pair_constraints]
  refine ⟨hFeasible, ?_⟩
  have hLinear (c : Fin m → Fin m → ℝ) {z : Fin m → Bool}
      {w : Fin m → Fin m → Bool} (hw : feasible z w) :
      linear c w = quadratic c z := by
    have hwAnd : w = fun i j => z i && z j := by
      funext i j
      exact (hFeasible z w).1 hw i j
    rw [hwAnd, linear_and_eq_quadratic]
  let candidates : Finset (Fin m → Bool) :=
    Finset.univ.filter (fun z => 0 < quadratic a z ∧ 0 < quadratic b z)
  have mem_candidates (z : Fin m → Bool) :
      z ∈ candidates ↔ 0 < quadratic a z ∧ 0 < quadratic b z := by
    simp [candidates]
  obtain ⟨z, hz⟩ := h₀
  obtain ⟨zOpt, hzOpt, hmax⟩ := Finset.exists_max_image candidates
    (fun z => quadratic a z / quadratic b z) ⟨z, (mem_candidates z).2 hz⟩
  have hOpt := (mem_candidates zOpt).1 hzOpt
  refine ⟨zOpt, hOpt, ?_⟩
  dsimp only
  intro t
  let wOpt : Fin m → Fin m → Bool := fun i j => zOpt i && zOpt j
  have hwOpt : feasible zOpt wOpt := (hFeasible zOpt wOpt).2 (fun _ _ => rfl)
  have haOpt : 0 < linear a wOpt := by simpa only [hLinear a hwOpt] using hOpt.1
  have hbOpt : 0 < linear b wOpt := by simpa only [hLinear b hwOpt] using hOpt.2
  have hwRatio : linear a wOpt / linear b wOpt = quadratic a zOpt / quadratic b zOpt := by
    rw [hLinear a hwOpt, hLinear b hwOpt]
  have hRatio (z : Fin m → Bool) (w : Fin m → Fin m → Bool) (hw : feasible z w)
      (ha : 0 < linear a w) (hb : 0 < linear b w) :
      linear a w / linear b w ≤ quadratic a zOpt / quadratic b zOpt := by
    rw [hLinear a hw, hLinear b hw]
    apply hmax z
    exact (mem_candidates z).2
      ⟨by simpa only [hLinear a hw] using ha, by simpa only [hLinear b hw] using hb⟩
  constructor
  · constructor
    · intro ht
      have hlt : t < linear a wOpt / linear b wOpt := by rwa [hwRatio]
      exact ⟨zOpt, wOpt, hwOpt, haOpt, hbOpt, sub_pos.mpr ((lt_div_iff₀ hbOpt).mp hlt)⟩
    · rintro ⟨z, w, hw, ha, hb, hres⟩
      exact ((lt_div_iff₀ hb).2 (sub_pos.mp hres)).trans_le (hRatio z w hw ha hb)
  · constructor
    · intro ht
      refine ⟨⟨zOpt, wOpt, hwOpt, haOpt, hbOpt, ?_⟩, ?_⟩
      · have heq : t = linear a wOpt / linear b wOpt := ht.trans hwRatio.symm
        exact sub_eq_zero.mpr (((eq_div_iff hbOpt.ne').1 heq).symm)
      · intro z w hw ha hb
        exact sub_nonpos.mpr ((div_le_iff₀ hb).1 ((hRatio z w hw ha hb).trans_eq ht.symm))
    · rintro ⟨⟨z, w, hw, ha, hb, hres⟩, hbound⟩
      have heq : t = linear a w / linear b w :=
        (eq_div_iff hb.ne').2 (sub_eq_zero.mp hres).symm
      have hle : quadratic a zOpt / quadratic b zOpt ≤ t := by
        rw [← hwRatio]
        exact (div_le_iff₀ hbOpt).2 (sub_nonpos.mp (hbound zOpt wOpt hwOpt haOpt hbOpt))
      exact le_antisymm (heq.le.trans (hRatio z w hw ha hb)) hle
