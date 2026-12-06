import OMAStatements.S_mo_336621

lemma oma_aux_rat (q p0 p1 p2 : ℚ)
    (h0 : ¬ (q < p1 ∧ p1 < p0 ∨ p0 < p1 ∧ p1 < q))
    (h0' : ¬ (q < p2 ∧ p2 < p0 ∨ p0 < p2 ∧ p2 < q))
    (h1 : ¬ (q < p0 ∧ p0 < p1 ∨ p1 < p0 ∧ p0 < q))
    (h1' : ¬ (q < p2 ∧ p2 < p1 ∨ p1 < p2 ∧ p2 < q))
    (h2 : ¬ (q < p0 ∧ p0 < p2 ∨ p2 < p0 ∧ p0 < q))
    (h2' : ¬ (q < p1 ∧ p1 < p2 ∨ p2 < p1 ∧ p1 < q))
    (a0 : q ≠ p0) (a1 : q ≠ p1) (a2 : q ≠ p2)
    (b01 : p0 ≠ p1) (b02 : p0 ≠ p2) (b12 : p1 ≠ p2) : False := by
  rcases lt_or_gt_of_ne a0 with c0 | c0 <;>
  rcases lt_or_gt_of_ne a1 with c1 | c1 <;>
  rcases lt_or_gt_of_ne a2 with c2 | c2 <;>
  rcases lt_or_gt_of_ne b01 with d01 | d01 <;>
  rcases lt_or_gt_of_ne b02 with d02 | d02 <;>
  rcases lt_or_gt_of_ne b12 with d12 | d12 <;>
  first
  | (exfalso; linarith)
  | (exact h0 (Or.inl ⟨by linarith, by linarith⟩))
  | (exact h0 (Or.inr ⟨by linarith, by linarith⟩))
  | (exact h0' (Or.inl ⟨by linarith, by linarith⟩))
  | (exact h0' (Or.inr ⟨by linarith, by linarith⟩))
  | (exact h1 (Or.inl ⟨by linarith, by linarith⟩))
  | (exact h1 (Or.inr ⟨by linarith, by linarith⟩))
  | (exact h1' (Or.inl ⟨by linarith, by linarith⟩))
  | (exact h1' (Or.inr ⟨by linarith, by linarith⟩))
  | (exact h2 (Or.inl ⟨by linarith, by linarith⟩))
  | (exact h2 (Or.inr ⟨by linarith, by linarith⟩))
  | (exact h2' (Or.inl ⟨by linarith, by linarith⟩))
  | (exact h2' (Or.inr ⟨by linarith, by linarith⟩))

open OMA.S_mo_336621 in
lemma oma_aux_key (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ¬ HasResolutionFan a b c := by
  rintro ⟨lo, hi, rays, _, _, e, he⟩
  have hv : ∀ i : Fin 3, (some (i, 0) : Vertex a b c) ∈ vertices a b c := by
    intro i
    fin_cases i <;> simp [vertices, armLength, ha, hb, hc]
  let o : vertices a b c := ⟨none, by simp [vertices]⟩
  let x : Fin 3 → vertices a b c := fun i => ⟨some (i, 0), hv i⟩
  have hadj : ∀ i, ((e o).val ≠ (e (x i)).val ∧ ¬ ∃ r ∈ rays,
      ((e o).val < r ∧ r < (e (x i)).val ∨ (e (x i)).val < r ∧ r < (e o).val)) := by
    intro i
    have := (he o (x i)).1 (by simp [o, x, adjacent])
    refine ⟨fun h => this.1 (e.injective (Subtype.ext h)), this.2⟩
  have hne : ∀ i j, i ≠ j → (e (x i)).val ≠ (e (x j)).val := by
    intro i j hij h
    have := e.injective (Subtype.ext h)
    have := congrArg (fun v : vertices a b c => v.val) this
    simp [x] at this
    exact hij this
  have hmem : ∀ i, (e (x i)).val ∈ rays := fun i => (e (x i)).property
  have hnot : ∀ i j, ¬ ((e o).val < (e (x j)).val ∧ (e (x j)).val < (e (x i)).val ∨
      (e (x i)).val < (e (x j)).val ∧ (e (x j)).val < (e o).val) := by
    intro i j hh
    exact (hadj i).2 ⟨_, hmem j, hh⟩
  exact oma_aux_rat (e o).val (e (x 0)).val (e (x 1)).val (e (x 2)).val
    (hnot 0 1) (hnot 0 2) (hnot 1 0) (hnot 1 2) (hnot 2 0) (hnot 2 1)
    (hadj 0).1 (hadj 1).1 (hadj 2).1 (hne 0 1 (by decide)) (hne 0 2 (by decide))
    (hne 1 2 (by decide))

theorem OMA.solution : type_of% @OMA.S_mo_336621.main := by
  refine ⟨fun n hn => oma_aux_key _ _ _ (by norm_num) (by norm_num) (by omega), ?_, ?_, ?_⟩ <;>
    exact oma_aux_key _ _ _ (by norm_num) (by norm_num) (by norm_num)
