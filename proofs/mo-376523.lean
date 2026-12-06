import OMAStatements.S_mo_376523

open OMA.S_mo_376523

namespace OMA.Aux376523

lemma sg_mul (sg : ℝˣ → ZMod 2) (hsg : ∀ u, sg u = if (u : ℝ) < 0 then 1 else 0) (a b : ℝˣ) :
    sg (a * b) = sg a + sg b := by
  have ha : (a : ℝ) ≠ 0 := a.ne_zero
  have hb : (b : ℝ) ≠ 0 := b.ne_zero
  simp only [hsg]
  rw [Units.val_mul]
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
  · have : 0 < (a : ℝ) * b := mul_pos_of_neg_of_neg h1 h2
    simp [h1, h2, not_lt.mpr this.le]; decide
  · have : (a : ℝ) * b < 0 := mul_neg_of_neg_of_pos h1 h2
    simp [h1, not_lt.mpr h2.le, this]
  · have : (a : ℝ) * b < 0 := mul_neg_of_pos_of_neg h1 h2
    simp [not_lt.mpr h1.le, h2, this]
  · have : 0 < (a : ℝ) * b := mul_pos h1 h2
    simp [not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr this.le]

lemma phi_exists (n : ℕ) : ∃ φ : Words n ℝ →+ ZMod 2, (∀ x ∈ relations n ℝ, φ x = 0) ∧
    φ (FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℝˣ))) ≠ 0 := by
  obtain ⟨sg, hsg⟩ : ∃ sg : ℝˣ → ZMod 2, ∀ u, sg u = if (u : ℝ) < 0 then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  let φ : Words n ℝ →+ ZMod 2 :=
    FreeAbelianGroup.lift (fun v : Fin n → ℝˣ => ∏ i, sg (v i))
  have phi_of : ∀ v : Fin n → ℝˣ, φ (FreeAbelianGroup.of v) = ∏ i, sg (v i) := by
    intro v; simp [φ]
  refine ⟨φ, ?_, ?_⟩
  · intro x hx
    have : relations n ℝ ≤ φ.ker := by
      apply (AddSubgroup.closure_le φ.ker).2
      intro y hy
      rcases hy with ⟨v, i, a, b⟩ | ⟨v, i, j, h, hs⟩
      · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, phi_of]
        have key : ∀ c : ℝˣ, ∏ j, sg (Function.update v i c j)
            = sg c * ∏ j ∈ (Finset.univ.erase i), sg (v j) := by
          intro c
          have : ∀ j, sg (Function.update v i c j) =
              Function.update (fun j => sg (v j)) i (sg c) j := by
            intro j
            exact Function.apply_update (fun _ => sg) v i c j
          simp only [this]
          rw [Finset.prod_update_of_mem (Finset.mem_univ i) (fun j => sg (v j)) (sg c),
            Finset.sdiff_singleton_eq_erase]
        rw [key, key, key, sg_mul sg hsg]
        ring
      · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, phi_of]
        have : sg (v i) = 0 ∨ sg (v j) = 0 := by
          by_cases h1 : (v i : ℝ) < 0
          · right
            have : ¬ (v j : ℝ) < 0 := by intro h2; linarith
            simp [hsg, this]
          · left
            simp [hsg, h1]
        rcases this with h0 | h0
        · exact Finset.prod_eq_zero (Finset.mem_univ i) h0
        · exact Finset.prod_eq_zero (Finset.mem_univ j) h0
    exact this hx
  · rw [phi_of]
    have : sg (-1 : ℝˣ) = 1 := by simp [hsg]
    simp [this]

lemma rel_zero (n : ℕ) (hn : 2 ≤ n) :
    FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℂˣ)) ∈ relations n ℂ := by
  set u : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero with hu
  have huu : u * u = -1 := by
    ext; simp [hu]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  set v : Fin n → ℂˣ := fun _ => -1 with hv
  set w : Fin n → ℂˣ := Function.update v i0 u with hw
  have mem : ∀ x, Relation n ℂ x → x ∈ relations n ℂ := fun x hx => AddSubgroup.subset_closure hx
  have r1 := mem _ (Relation.multilinear v i0 u u)
  rw [huu] at r1
  have e1 : Function.update v i0 (-1) = v := by
    apply Function.update_eq_self_iff.mpr; rfl
  rw [e1] at r1
  have r2 := mem _ (Relation.multilinear w i1 (-1) (-1))
  have e2 : Function.update w i1 (-1) = w := by
    apply Function.update_eq_self_iff.mpr
    simp [hw, hv, Function.update_of_ne h01]
  rw [e2, show ((-1 : ℂˣ) * -1) = 1 by simp] at r2
  have r3 := mem _ (Relation.multilinear w i1 1 1)
  rw [show ((1 : ℂˣ) * 1) = 1 by simp] at r3
  have h := (relations n ℂ).sub_mem ((relations n ℂ).sub_mem r1 r2) r3
  convert h using 1
  abel

end OMA.Aux376523

theorem OMA.solution : type_of% @OMA.S_mo_376523.main := by
  intro n hn H
  obtain ⟨A, _, _, e, he⟩ := H ℝ
  obtain ⟨φ, hφ0, hφ1⟩ := OMA.Aux376523.phi_exists n
  let f : ℝ →ₐ[ℝ] ℂ := Algebra.ofId ℝ ℂ
  let x : Words n ℝ := FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℝˣ))
  have h1 := he ℝ ℂ f x
  have h2 := he ℝ ℂ f 0
  have hm : FreeAbelianGroup.map (fun (v : Fin n → ℝˣ) i => Units.map f.toMonoidHom (v i)) x
      = FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℂˣ)) := by
    simp only [x, FreeAbelianGroup.map_of_apply]
    congr 1
    funext i
    ext
    simp [f]
  have hz : classOf (FreeAbelianGroup.map (fun (v : Fin n → ℝˣ) i => Units.map f.toMonoidHom (v i)) x)
      = (0 : Milnor n ℂ) := by
    rw [hm]
    exact (QuotientAddGroup.eq_zero_iff _).2 (OMA.Aux376523.rel_zero n hn)
  have h0 : FreeAbelianGroup.map (fun (v : Fin n → ℝˣ) i => Units.map f.toMonoidHom (v i)) (0 : Words n ℝ)
      = 0 := map_zero _
  rw [hz] at h1
  rw [h0] at h2
  have h5 : classOf (0 : Words n ℝ) = (0 : Milnor n ℝ) := map_zero _
  rw [h5] at h2
  have h6 : f.comp (e ℝ (classOf x)) = f.comp (e ℝ 0) := by
    rw [← h1, ← h2]
    congr 1
  have h7 : e ℝ (classOf x) = e ℝ 0 := by
    ext a
    have := congrArg (fun g => g a) h6
    exact f.toRingHom.injective this
  have h8 := (e ℝ).injective h7
  have h9 : classOf x = 0 := h8
  have h10 : x ∈ relations n ℝ := (QuotientAddGroup.eq_zero_iff _).1 h9
  exact hφ1 (hφ0 x h10)
